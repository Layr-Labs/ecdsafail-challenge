#define main lifetime_driver
#include "life.cpp"
#undef main
#include <unordered_map>
#include <array>
#include <set>
#include <fstream>
#include <iostream>
using BinKey=uint64_t;
struct Expr{char op;u a,b;};
struct Algebra{
 std::vector<Expr> e{{'c',0,0}};
 std::unordered_map<BinKey,u> xc,ac;
 u variable(){e.push_back({'v',0,0});return u(e.size()-1)*2;}
 u node(char op,u a,u b){if(a>b)std::swap(a,b);auto &cache=op=='^'?xc:ac;
  BinKey k=(BinKey(a)<<32)|b;auto it=cache.find(k);if(it!=cache.end())return it->second;
  if(cache.size()>200000)cache.clear();e.push_back({op,a,b});u id=u(e.size()-1)*2;cache[k]=id;return id;}
 bool xor_child(u y,u x,u&z){auto n=e[y/2];if(n.op=='^'&&(n.a==x||n.b==x)){z=n.a^n.b^x;return true;}return false;}
 u xx(u a,u b){u par=(a^b)&1;a&=~1u;b&=~1u;if(!a||a==b)return (a^b)^par;if(!b)return a^par;
  u z;if(xor_child(a,b,z)||xor_child(b,a,z))return z^par;
  return node('^',a,b)^par;}
 u aa(u a,u b){if(!a||!b||a==(b^1u))return 0;if(a==1||a==b)return b;if(b==1)return a;return node('&',a,b);}
 u mux(u guard,u old,u val){if(!guard||old==val)return old;if(guard==1)return val;return xx(old,aa(guard,xx(old,val)));}
};
