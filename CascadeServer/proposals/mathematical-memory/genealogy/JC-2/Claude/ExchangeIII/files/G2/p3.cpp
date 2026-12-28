#include <bits/stdc++.h>
using namespace std;typedef vector<int> V;int n;
// permutations; op0 reads the set R (bits), op1 reads nothing (or also R1). min list telling all apart; BFS on ordered partition with positions
int solve(const vector<V>&f,const vector<int>&r,int cap){typedef array<signed char,16> A;auto key=[&](A&a){ // a[pos]=class of the start now at pos; canon
  A c;c.fill(0);signed char m[16];memset(m,-1,16);int k=0;for(int i=0;i<n;i++){if(m[a[i]]<0)m[a[i]]=k++;c[i]=m[a[i]];}return make_pair(c,k);};
 A a;a.fill(0);set<A> seen{a};vector<A> cur{a};int d=0;while(cur.size()){vector<A> nx;for(auto&x:cur)for(size_t e=0;e<f.size();e++){A b;b.fill(0);for(int i=0;i<n;i++)b[f[e][i]]=x[i]*2+(r[e]>>i&1);auto [c,k]=key(b);if(k==n)return d+1;if(seen.insert(c).second)nx.push_back(c);}cur=nx;d++;}
 return -1;}
int main(int c,char**v){n=atoi(v[1]);int K=atoi(v[2]);double T=atof(v[3]);mt19937 g(5);int best=0;long cnt=0;auto t0=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){cnt++;vector<V> f;vector<int> r;for(int j=0;j<K;j++){V p(n);iota(p.begin(),p.end(),0);if(g()%2)shuffle(p.begin(),p.end(),g);else swap(p[g()%n],p[g()%n]);f.push_back(p);r.push_back(j?0:(g()%2?1:3));}
 int d=solve(f,r,99);if(d>best){best=d;printf("%d:",d);for(auto&p:f){printf(" ");for(int x:p)printf("%d",x);}printf(" R%d\n",r[0]);}}
 printf("n=%d ops=%d best %d of %ld, C=%d\n",n,K,best,cnt,n*(n-1)/2);}