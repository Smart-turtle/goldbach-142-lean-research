// Finite search only. Inputs and buffer sizes are checked in replay.py.
#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif
// Finite tape fragments. Each unfinished walk has a unique first missing entry.
// A trace cannot read outside its window, including a blank outside the interval.
typedef unsigned W;
typedef unsigned long long U;
#define bit(i) (1u<<(i))
#define ub(i) (1ull<<(i))
typedef struct {int h,q,w,s;} Run;
typedef struct {int x,t,y,u,limit,width,init,end;} Test;
typedef struct {int m[40],n,njob,depth,flags,limit,ways,part,nsol,halt;W allow,dirs[2][4],unknown[2];U cap;int divstep,partition;U holes;
 Test*z;int *out;U stats[32],incoming[80];} Plan;
typedef struct {W mask[4];} Set;
static inline W allow(W mask,W used){W open=mask&~used;return (mask&used)|(open&-open);}
static inline int dist(int h,int y,W need){
 int lo=h<y?h:y,hi=h>y?h:y;
 if(!need)return hi-lo;
 int p=__builtin_ctz(need),q=31-__builtin_clz(need);
 return hi-lo+2*((p<lo?lo-p:0)+(q>hi?q-hi:0));
}
static inline int step(Plan*p,Run*x,Test a){
 int h=x->h,q=x->q,v=x->w,t=x->s;
 while(1){
  if(h==a.y&&q==a.u&&v==a.end&&t<a.limit)return 48;
  if((unsigned)h>=a.width||!t)return -1;
  if((p->flags&1)&&t<dist(h,a.y,v^a.end))return -1;
  int id=2*q+(v>>h&1),u=p->m[id];
  if(u<0){
   if(u==-1)return -1;
   *x=(Run){h,q,v,t};return id;
  }
  p->stats[3]++;t--;v=(v&~bit(h))|((u&1)<<h);h+=(u&2)-1;q=u>>2;
 }
}
// For one remaining action, its last occurrence goes into the fixed reverse cone.
static inline int last(Plan*p,Run x,Test a,int id,Set*opt){
 Run r[54];r[0]=(Run){a.y,a.u,a.end,0};Set possible={0};
 for(int j=0,n=1;j<n;j++){
  Run z=r[j];W dest=bit(z.q);
  for(int dr=0;dr<=2;dr+=2){
   int b=z.h+1-dr;if((unsigned)b>=a.width)continue;
   int kind=dr+(z.w>>b&1);
   int before=(z.w&~bit(b))|((id&1)<<b);
   int same=b==x.h&&before==x.w;
   if(same||(z.s+2<=x.s&&dist(x.h+dr-1,b,before^((x.w&~bit(x.h))|((kind&1)<<x.h)))<=x.s-z.s-2))
    possible.mask[kind]|=dest;
   if(z.s+1>=x.s)continue;
   U prev=p->incoming[z.q*4+kind];
   while(prev){
    int k=__builtin_ctzll(prev);prev&=prev-1;
    int old=(z.w&~bit(b))|((k&1)<<b);
    if(dist(b,x.h,old^x.w)>x.s-z.s-1)continue;
    if(n>=54)return 1;
    r[n++]=(Run){b,k>>1,old,z.s+1};
   }
  }
 }
 W any=0;
 for(int k=0;k<4;k++)any|=(opt->mask[k]&=possible.mask[k]);return !!any;
}
// For a selected write and direction, intersect states feasible for one more step.
static inline W ahead(Plan*p,Test a,int h,int w,int t,W available){
 int b=(w>>h)&1;
 W mask=p->unknown[b];
 for(int r=0;r<4;r++){
  int y=h+(r&2)-1,z=(w&~bit(h))|((r&1)<<h);
  if(y==a.y && z==a.end)mask|=p->dirs[b][r];
  if((unsigned)y<a.width&&t>1&&dist(y,a.y,z^a.end)<t)mask|=p->dirs[b][r];
 }
 return available&mask;
}
typedef struct {int id,value,h,w,len;} Edge;
// A complete path to a fixed target has a last occurrence of an open instruction.
// Enumerate the fixed suffix first, then constrain its predecessor and charge its full length.
static int sink(Plan*p,Test a,Run x,Set c,int k,U need,int spare,W used,Edge*out,int lim){
 Run tree[32];tree[0]=(Run){a.y,a.u,a.end,0};int total=0;
 U holes=p->holes;
 if(!spare)holes&=need;
 W free=bit(p->n)-1;free&=~used;
 if(free)free^=free&-free;
 while(free){int i=__builtin_ctz(free);free&=free-1;holes&=~(3ull<<(2*i));}
 for(int i=0,count=1;i<count;i++){
  Run z=tree[i];int left=x.s-z.s-1;if(left<0)continue;
  for(int dr=0;dr<=2;dr+=2){
   int b=z.h+1-dr;if((unsigned)b>=a.width)continue;
   int w=z.w&~bit(b);int v=z.q*4+dr+(z.w>>b&1);
   if(left>=1){
    U prev=p->incoming[v];
    while(prev){
     int j=__builtin_ctzll(prev);prev&=prev-1;
     int old=w|((j&1)<<b);
     if(dist(x.h,b,x.w^old)>left)continue;
     if(count==32)return -1;
     tree[count++]=(Run){b,j>>1,old,z.s+1};
    }
   }
   if(!(p->allow&bit(z.q)))continue;
   U candidates=holes;
   if(!(c.mask[v&3]&bit(v>>2)))candidates&=~ub(k);
   int parity=left-((x.h^b)&1);
   if(parity<0)continue;
   if(parity<2&&x.h==b)candidates&=ub(k);
   while(candidates){
    int j=__builtin_ctzll(candidates);candidates&=candidates-1;
    int old=w|((j&1)<<b);
    if(dist(x.h,b,x.w^old)>left)continue;
    if(j==k){
     if(!(x.h==b&&x.w==old)&&(left<1||dist(x.h+dr-1,b,((x.w&~bit(x.h))|((v&1)<<x.h))^old)>left-1))continue;
    }
    if(total>=lim)return -1;
    out[total++]=(Edge){j,v,b,old,z.s+1};
   }
  }
 }
 return total;
}
static void go(Plan*p,Run*from,W active,int d,W used){
 if(++p->stats[1]>p->cap){p->halt=1;return;}
 p->stats[10+d]++;
 int cost=p->depth-d;W left=active;
 Run r[28];int id[28];U need=0;int best=-1,score=999999;int freq[40];W active0=active;
 while(left){
  int i=__builtin_ctz(left);left&=left-1;
  r[i]=from[i];
  int k=step(p,&r[i],p->z[i]);id[i]=k;
  if(k==48){active^=bit(i);continue;}
  if(k<0||!cost)return;
  if(p->flags&32){if(!(need&ub(k)))freq[k]=0;freq[k]++;}
  need|=ub(k);
  int s=r[i].s;
  if(p->flags&16)s=32*(s-dist(r[i].h,p->z[i].y,r[i].w^p->z[i].end))+s;
  if(p->flags&64)s-=12*(2*(r[i].h<p->z[i].y?1:-1)+__builtin_popcount(r[i].w^p->z[i].end));
  if(p->flags&2){
   int b=r[i].h==0||(r[i].h==p->z[i].width-1);
   s=s-200*b;
  }
  if(s<score){score=s;best=i;}
 }
 if(!active){
  int*z=p->out+p->n*2*p->nsol++;
  for(int j=0;j<2*p->n;j++)z[j]=p->m[j];
  if(p->nsol>=p->limit)p->halt=2;
  return;
 }
 int spare=cost-__builtin_popcountll(need);
 if(spare<0){p->stats[4]++;return;}
 if(p->flags&32){
  W q=active;
  while(q){int i=__builtin_ctz(q);q&=q-1;
   if(freq[id[i]]>freq[id[best]])best=i;
  }
 }
 int k=id[best];// multiple tests may touch this exact position
 W states=allow(p->allow,used);Set opt={{states,states,states,states}};
 left=active;
 while(left){
  int i=__builtin_ctz(left);left&=left-1;
  if(id[i]!=k)continue;
  Run x=r[i];Test a=p->z[i];
  if((p->flags&4)&&cost==1&&!last(p,x,a,k,&opt)){p->stats[5]++;return;}
  W any=0;
  for(int m=0;m<4;m++){
   if(!opt.mask[m])continue;
   int h=x.h+(m&2)-1,w=(x.w&~bit(x.h))|((m&1)<<x.h);
   int final=(h==a.y&&w==a.end);
   if((unsigned)h>=a.width||x.s==1){opt.mask[m]&=final?bit(a.u):0;any|=opt.mask[m];continue;}
   if((p->flags&1)&&dist(h,a.y,w^a.end)>=x.s)opt.mask[m]=0;
   if((p->flags&128)&&opt.mask[m]){
    W end=final?(opt.mask[m]&bit(a.u)):0;
    opt.mask[m]=end|ahead(p,a,h,w,x.s-1,opt.mask[m]);
   }
   if(!spare&&(p->flags&8)){
    W nx=opt.mask[m];int b=w>>h&1;
    if(final)nx&=~bit(a.u);
    while(nx){
     int q=__builtin_ctz(nx);nx&=nx-1;
     int j=2*q+b;
     if(p->m[j]<0&&!(need&ub(j)))opt.mask[m]&=~bit(q);
    }
   }
   any|=opt.mask[m];
  }
  if(!any)return;
 }
 if(cost>=2&&(p->flags&256)&&(!((p->flags&1024)&&!d))){
  int bound=0;for(int i=0;i<4;i++)bound+=__builtin_popcount(opt.mask[i]);
  if(p->flags&512)bound=bound/2;
  if(p->flags&2048)bound=bound/2;
  if(bound>=5){
   Edge es[76];Test orig=p->z[best];Run pos=r[best];
   int entries=sink(p,orig,pos,opt,k,need,spare,used,es,bound-1);
   if(entries>=0){
    p->stats[6]++;p->stats[7]+=entries;
    for(int j=0;j<entries;j++){
     Edge a=es[j];int h=a.id,v=a.value,m=v&3;
     if(!d&&j%p->ways!=p->part)continue;
     if(d==1&&j%p->divstep!=p->partition)continue;
     p->z[best].y=a.h;p->z[best].u=h>>1;p->z[best].end=a.w;
     r[best].s=pos.s-a.len;
     p->m[h]=v;p->incoming[v]|=ub(h);p->holes^=ub(h);
     if(p->flags&128){p->unknown[h&1]^=bit(h>>1);p->dirs[h&1][m]|=bit(h>>1);}
     go(p,r,active,d+1,used|bit(h>>1));
     if(p->flags&128){p->unknown[h&1]|=bit(h>>1);p->dirs[h&1][m]^=bit(h>>1);}
     p->incoming[v]&=~ub(h);p->m[h]=-2;p->holes|=ub(h);
     if(p->halt)break;
    }
    p->z[best]=orig;
    return;
   }
  }
 }
 for(int m=0;m<4;m++){
  W nx=opt.mask[m];
  while(nx){
   int q=__builtin_ctz(nx);nx&=nx-1;
   int v=q*4+m;if(!d&&v%p->ways!=p->part)continue;
   if(d==1&&v%p->divstep!=p->partition)continue;
   p->m[k]=v;p->incoming[v]|=ub(k);p->holes^=ub(k);
   if(p->flags&128){p->unknown[k&1]^=bit(k>>1);p->dirs[k&1][m]|=bit(k>>1);}
   go(p,r,active,d+1,used|bit(q));
   if(p->flags&128){p->unknown[k&1]|=bit(k>>1);p->dirs[k&1][m]^=bit(k>>1);}
   p->incoming[v]&=~ub(k);p->m[k]=-2;p->holes|=ub(k);
   if(p->halt)return;
  }
 }
}
EXPORT int chip(int*m,Test*z,int*cfg,U cap,int*out,U*stats){
 Plan a;Plan*p=&a;W used=cfg[8];
 int n=cfg[0],nz=cfg[1],d=cfg[2];
 if(n>19||n<2||nz>28||d>21||d<0||nz<1)return -1;
 p->n=n;p->njob=nz;p->depth=d;p->flags=cfg[3];p->limit=cfg[4];p->allow=cfg[5];p->part=cfg[6];p->ways=cfg[7];
 p->divstep=cfg[9];p->partition=cfg[10];
 for(int j=0;j<2;j++){
  p->unknown[j]=0;for(int k=0;k<4;k++)p->dirs[j][k]=0;
 }
 p->holes=0;p->nsol=p->halt=0;p->cap=cap;p->out=out;Test copy[28];for(int ii=0;ii<nz;ii++)copy[ii]=z[ii];p->z=copy;
 for(int j=0;j<32;j++)p->stats[j]=0;
 for(int j=0;j<80;j++)p->incoming[j]=0;
 for(int j=0;j<2*n;j++){
  int v=m[j];p->m[j]=v;
  if(v==-2){p->unknown[j&1]|=bit(j>>1);p->holes|=ub(j);}
  else if(v>=0)p->dirs[j&1][v&3]|=bit(j>>1);if(v!=-2)used|=bit(j>>1);
  if(v>=0){p->incoming[v]|=ub(j);used|=bit(v>>2);}
 }
 Run x[28];
 for(int j=0;j<nz;j++){
  x[j]=(Run){z[j].x,z[j].t,z[j].init,z[j].limit};
  used|=bit(z[j].t)|bit(z[j].u);
 }
 go(p,x,bit(nz)-1,0,used);
 for(int j=0;j<32;j++)stats[j]=p->stats[j];stats[0]=p->halt;
 return p->nsol;
}
