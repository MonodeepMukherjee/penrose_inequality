/* Kernels for scripts/atg_figures.py: geodesics of the slice, and line integral convolution.
   Built by that script with: cc -O3 -ffast-math -shared -fPIC */
#include <math.h>
#include <stdint.h>

/* Geodesics of psi^4 delta are light rays in a medium of index n = psi^2:
   x'' = grad(n^2)/2 with |x'| = n. Two holes of alpha = a[k] at c[k]. For every start
   direction: fate 0 (far away) or k+1 (through hole k), and the final direction. A ray that
   crosses hole k is followed until it is deep in the other end, where its direction is
   reflected by the inversion x -> c + (x-c)/|x-c|^2. */
void trace(int n, const float *dir, const float *eye, int nh, const float *c, const float *a,
           float *out) {
  for (int i = 0; i < n; i++) {
    float x = eye[0], y = eye[1], z = eye[2];
    float u = dir[3*i], v = dir[3*i+1], w = dir[3*i+2];
    int fate = 0; float path = 0;
    { float p = 1; for (int k = 0; k < nh; k++) { float X=x-c[3*k],Y=y-c[3*k+1],Z=z-c[3*k+2];
        p += a[k]/sqrtf(X*X+Y*Y+Z*Z); } u *= p*p; v *= p*p; w *= p*p; }
    for (int s = 0; s < 420; s++) {
      float k1[6], X0=x,Y0=y,Z0=z,U0=u,V0=v,W0=w, px=x,py=y,pz=z,pu=u,pv=v,pw=w;
      float sx=0,sy=0,sz=0,su=0,sv=0,sw=0, h=0;
      for (int st = 0; st < 4; st++) {
        float p = 1, gx=0, gy=0, gz=0, rmin=1e9f; int kmin=0;
        for (int k = 0; k < nh; k++) {
          float X=px-c[3*k],Y=py-c[3*k+1],Z=pz-c[3*k+2], r2=X*X+Y*Y+Z*Z, ir=1/sqrtf(r2);
          float t=a[k]*ir, q=t*ir*ir; p+=t; gx-=q*X; gy-=q*Y; gz-=q*Z;
          if (r2 < rmin) { rmin=r2; kmin=k; }
        }
        float f = 2*p*p*p;
        k1[0]=pu;k1[1]=pv;k1[2]=pw;k1[3]=f*gx;k1[4]=f*gy;k1[5]=f*gz;
        if (st == 0) {
          float r = sqrtf(rmin);
          if (r < 0.02f*a[kmin]) { fate = kmin+1; break; }
          h = 0.07f * r / (p*p);
        }
        float wt = (st==0||st==3) ? 1.f/6 : 1.f/3, d = st==2 ? 1.f : .5f;
        sx+=wt*k1[0];sy+=wt*k1[1];sz+=wt*k1[2];su+=wt*k1[3];sv+=wt*k1[4];sw+=wt*k1[5];
        px=X0+d*h*k1[0];py=Y0+d*h*k1[1];pz=Z0+d*h*k1[2];
        pu=U0+d*h*k1[3];pv=V0+d*h*k1[4];pw=W0+d*h*k1[5];
      }
      if (fate) break;
      x=X0+h*sx;y=Y0+h*sy;z=Z0+h*sz;u=U0+h*su;v=V0+h*sv;w=W0+h*sw; path+=h;
      if (x*x+y*y+z*z > 3600 && x*u+y*v+z*w > 0) break;
    }
    float m = 1/sqrtf(u*u+v*v+w*w); u*=m; v*=m; w*=m;
    if (fate) {
      const float *q = c+3*(fate-1); float X=x-q[0],Y=y-q[1],Z=z-q[2], r2=X*X+Y*Y+Z*Z;
      float t = 2*(X*u+Y*v+Z*w)/r2; u-=t*X; v-=t*Y; w-=t*Z;
    }
    out[4*i]=u; out[4*i+1]=v; out[4*i+2]=w; out[4*i+3]=(float)fate;
  }
}

/* Ricci tensor of psi^4 delta in the half plane of two holes at (0, +-b), from psi only:
   R_ij = -2 psi_ij/psi + 6 psi_i psi_j/psi^2 - 2 |grad psi|^2/psi^2 delta_ij (psi harmonic).
   e receives the in-plane eigenvector of the larger eigenvalue, lam both eigenvalues. */
static void ricci(float x, float z, float b, float *ex, float *ez, float *l1, float *l2) {
  float p=1, px=0, pz=0, xx=0, xz=0, zz=0;
  for (int k=-1;k<2;k+=2) { float Z=z-k*b, r2=x*x+Z*Z+1e-8f, i1=.5f/sqrtf(r2), i3=i1/r2, i5=3*i3/r2;
    p+=i1; px-=i3*x; pz-=i3*Z; xx+=i5*x*x-i3; zz+=i5*Z*Z-i3; xz+=i5*x*Z; }
  float g=2*(px*px+pz*pz)/(p*p);
  float A=-2*xx/p+6*px*px/(p*p)-g, C=-2*zz/p+6*pz*pz/(p*p)-g, B=-2*xz/p+6*px*pz/(p*p);
  float m=.5f*(A+C), d=.5f*(A-C), s=sqrtf(d*d+B*B)+1e-20f;
  *l1=(m+s)/(p*p*p*p); *l2=(m-s)/(p*p*p*p);
  float ux=d+s, uz=B; if (ux*ux+uz*uz < 1e-12f*s*s) { ux=-B; uz=s-d; if (ux==0&&uz==0) uz=1; }
  float q=1/sqrtf(ux*ux+uz*uz); *ex=ux*q; *ez=uz*q;
}

/* One strip of rows [y0, y1) of a w x h image; units: pixel size px, centre at the middle. */
void lic(int w, int h, int y0, int y1, float px, float b, int len, int which, int nw,
         const float *noise, float *out) {
  for (int j=y0;j<y1;j++) for (int i=0;i<w;i++) {
    float X0=(j-.5f*h)*px, Z0=(i-.5f*w)*px, ex,ez,l1,l2, sum=0, wt=0;
    ricci(X0,Z0,b,&ex,&ez,&l1,&l2);
    if (which) { float t=ex; ex=-ez; ez=t; }
    for (int dir=-1;dir<2;dir+=2) {
      float x=X0,z=Z0,dx=dir*ex,dz=dir*ez;
      for (int s=0;s<len;s++) {
        float fj=x/px+.5f*h, fi=z/px+.5f*w;
        int a=((int)floorf(fj*.5f))&(nw-1), c=((int)floorf(fi*.5f))&(nw-1);
        float k=.5f+.5f*cosf(3.14159265f*s/len); sum+=k*noise[a*nw+c]; wt+=k;
        float vx,vz,m1,m2; ricci(x,z,b,&vx,&vz,&m1,&m2);
        if (which) { float t=vx; vx=-vz; vz=t; }
        if (vx*dx+vz*dz<0) { vx=-vx; vz=-vz; }
        dx=vx; dz=vz; x+=1.5f*px*dx; z+=1.5f*px*dz;
      }
    }
    float *o=out+3*((long)(j-y0)*w+i); o[0]=sum/wt; o[1]=l1; o[2]=l2;
  }
}

static float legendre(int l, float x) {
  float a = 1, b = x;
  for (int k = 1; k < l; k++) { float t = ((2*k+1)*x*b - k*a)/(k+1); a = b; b = t; }
  return b;
}

/* Value at p/|p| of the mean of P_l(direction . v_i), scaled by 1/top; r receives |p|. */
static float field(const float *v, int nv, int l, float top, float x, float y, float z, float *r) {
  float R = sqrtf(x*x+y*y+z*z) + 1e-9f, s = 0;
  for (int i = 0; i < nv; i++) s += legendre(l, (x*v[3*i]+y*v[3*i+1]+z*v[3*i+2])/R);
  *r = R; return s/(nv*top);
}

/* Orthographic view along z of the surface r = 1 + peak * field, rows [y0, y1) of an n x n
   image covering [-e, e]^2. out: z (or -9 outside) and the field value. */
void solid(int n, int y0, int y1, float e, const float *v, int nv, int l, float top, float peak,
           float *out) {
  for (int j = y0; j < y1; j++) for (int i = 0; i < n; i++) {
    float X = ((i+.5f)/n*2-1)*e, Y = -((j+.5f)/n*2-1)*e, r, f = 0, z = e, *o = out+2*((j-y0)*n+i);
    o[0] = -9; o[1] = 0;
    for (int s = 0; s < 64; s++, z -= .025f) {
      f = field(v, nv, l, top, X, Y, z, &r);
      if (r < 1 + peak*f) {
        float lo = z, hi = z+.025f;
        for (int b = 0; b < 16; b++) { float m = .5f*(lo+hi); f = field(v, nv, l, top, X, Y, m, &r);
          if (r < 1 + peak*f) lo = m; else hi = m; }
        o[0] = lo; o[1] = f; break;
      }
    }
  }
}
