#include <bits/stdc++.h>
using namespace std; typedef vector<int> V;
int n;
struct Sys{vector<V> f,r;};
bool later(const vector<V>&f){ // f(e x) in e(orbit x)
 int k=f.size(); vector<int> orb(n);
 for(int x=0;x<n;x++){int o=1<<x,p=0;while(p!=o){p=o;for(int y=0;y<n;y++)if(o>>y&1)for(auto&g:f)o|=1<<g[y];}orb[x]=o;}
 for(int e=0;e<k;e++)for(int x=0;x<n;x++){int im=0;for(int y=0;y<n;y++)if(orb[x]>>y&1)im|=1<<f[e][y];
  for(int g=0;g<k;g++)if(!(im>>f[g][f[e][x]]&1))return false;}
 return true;}
bool comm(const vector<V>&f){for(auto&a:f)for(auto&b:f)for(int x=0;x<n;x++)if(a[b[x]]!=b[a[x]])return false;return true;}
V canon(const V&a){V m(64,-1),c(n);int k=0;for(int i=0;i<n;i++){if(m[a[i]]<0)m[a[i]]=k++;c[i]=m[a[i]];}return c;}
// returns {len settle, len complete, m}
array<int,3> solve(const Sys&s){int k=s.f.size();
 vector<V> dis(n,V(n)),mg(n,V(n));bool ch=true;for(int i=0;i<n;i++)mg[i][i]=1;
 while(ch){ch=false;for(int x=0;x<n;x++)for(int y=0;y<n;y++)for(int e=0;e<k;e++){
  if(!dis[x][y]&&(s.r[e][x]!=s.r[e][y]||dis[s.f[e][x]][s.f[e][y]]))dis[x][y]=1,ch=true;
  if(!mg[x][y]&&mg[s.f[e][x]][s.f[e][y]])mg[x][y]=1,ch=true;}}
 vector<pair<V,V>> q;vector<int>d;set<pair<V,V>> seen;V id(n);iota(id.begin(),id.end(),0);
 q.push_back({id,V(n,0)});d.push_back(0);seen.insert(q[0]);int c=-1;
 for(size_t i=0;i<q.size();i++){auto [w,p]=q[i];bool ok=true;for(int x=0;x<n&&ok;x++)for(int y=0;y<n;y++)if(w[x]!=w[y]&&(mg[w[x]][w[y]]||(p[x]==p[y]&&dis[w[x]][w[y]]))){ok=false;break;}
  if(ok){c=i;break;}
  for(int e=0;e<k;e++){V w2(n),p2(n);for(int x=0;x<n;x++){w2[x]=s.f[e][w[x]];p2[x]=p[x]*n+s.r[e][w[x]];}p2=canon(p2);if(seen.insert({w2,p2}).second){q.push_back({w2,p2});d.push_back(d[i]+1);}}}
 auto cls=[&](int i){V b(n,0);for(int x=0;x<n;x++)b[q[i].second[x]]|=1<<q[i].first[x];set<int>t(b.begin(),b.end());t.erase(0);return t;};
 set<int> G=cls(c);int im=0;for(int x=0;x<n;x++)im|=1<<q[c].first[x];
 vector<int> st(G.begin(),G.end());while(st.size()){int B=st.back();st.pop_back();for(auto&g:s.f){int C=0;for(int y=0;y<n;y++)if(B>>y&1)C|=1<<g[y];if(G.insert(C).second)st.push_back(C);}}
 int a=0;for(;a<=c;a++){bool ok=true;for(int B:cls(a)){bool t=false;for(int C:G)if(!(B&~C)){t=true;break;}if(!t){ok=false;break;}}if(ok)break;}
 return {d[a],d[c],__builtin_popcount(im)};}
int main(int ac,char**av){n=atoi(av[1]);int k=atoi(av[2]);long lim=atol(av[3]);double T=atof(av[4]);int mode=ac>5?atoi(av[5]):0;
 mt19937 g(7);int N=1;for(int i=0;i<n;i++)N*=n;map<int,array<int,4>> best;map<int,Sys> arg;auto t0=chrono::steady_clock::now();long cnt=0,tr=0;
 vector<V> parts;{V p(n);function<void(int,int)> go=[&](int i,int m){if(i==n){parts.push_back(p);return;}for(int j=0;j<=m;j++){p[i]=j;go(i+1,max(m,j+1));}};go(0,0);}
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){tr++;Sys s;
  if(mode==2){V p(n);for(int j=0;j<k;j++){iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),g);s.f.push_back(p);}}
  else for(int j=0;j<k;j++){V a(n);for(auto&x:a)x=g()%n; if(mode==1&&j){ // power-ish commuting tries
     } s.f.push_back(a);}
  bool C=comm(s.f); if(mode==1&&!C)continue; if(!C&&!later(s.f))continue;
  for(int it=0;it<20;it++){s.r.clear();for(int j=0;j<k;j++)s.r.push_back(g()%2?V(n,0):parts[g()%parts.size()]);cnt++;
   auto a=solve(s);auto&b=best[a[2]];b[0]=max(b[0],a[0]);if(a[1]>b[1])arg[a[2]]=s;b[1]=max(b[1],a[1]);if(C){b[2]=max(b[2],a[0]);b[3]=max(b[3],a[1]);}}}
 printf("n=%d k=%d systems %ld\n",n,k,cnt);for(auto&[m,b]:best){printf(" m=%d settle %d complete %d | commuting settle %d complete %d | bound %d ; ex",m,b[0],b[1],b[2],b[3],n-m+(m-1)*(m-1));for(auto&v:arg[m].f){printf(" f");for(int x:v)printf("%d",x);}for(auto&v:arg[m].r){printf(" r");for(int x:v)printf("%d",x);}puts("");}}
