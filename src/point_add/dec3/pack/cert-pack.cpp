#define main unused_symbolic_main
#include "algebra.hpp"
#undef main
#include <cstring>
#include <numeric>
#include <string>
#include <limits>
#include <stdexcept>
#include <map>

struct Edit {u start,end;std::vector<Gate> out;};
std::vector<Edit> read_edits(const char *path){
 std::vector<Edit> edits;if(!strcmp(path,"-"))return edits;
 std::ifstream f(path,std::ios::binary);assert(f);
 u h[3];while(f.read((char*)h,sizeof(h))){
  Edit e{h[0],h[1],std::vector<Gate>(h[2])};assert(f.read((char*)e.out.data(),e.out.size()*sizeof(Gate)));
  assert(edits.empty()||edits.back().end<=e.start);edits.push_back(std::move(e));
 }return edits;
}
int main(int argc,char **argv){
 if(argc!=5){std::cerr<<"pack raw_path edits_path cap modified.raw\n";return 1;}
 const u cap=std::stoul(argv[3]);assert(cap>=512&&cap<=1260);
 File raw(argv[1]);assert(!memcmp(raw.data,"QECCOPS1",8));
 const Gate* src=(const Gate*)(raw.data+16);u n=(raw.size-16)/sizeof(Gate);
 auto edits=read_edits(argv[2]);
 std::vector<Gate> prog;prog.reserve(n+100000);size_t j=0;
 for(u i=0;i<n;){if(j<edits.size()&&i==edits[j].start){auto &e=edits[j++];prog.insert(prog.end(),e.out.begin(),e.out.end());i=e.end;}else prog.push_back(src[i++]);}
 assert(j==edits.size());std::vector<std::array<u,3>> next(prog.size());std::array<u,1260> touch;touch.fill(U);
 for(u i=prog.size();i-->0;){auto &g=prog[i];u k=0;for(l q:{g.b,g.a,g.t}){if(q!=L){assert(q<1260);next[i][k]=touch[q];touch[q]=i;}++k;}}
 using Regs=std::array<u,1260>;Regs q{},phys,logical;phys.fill(U);logical.fill(U);
 for(u k=0;k<cap;k++)phys[k]=logical[k]=k;
 Algebra al;for(u k=0;k<512;k++)q[k]=al.variable();
 std::vector<u> bits(60000);for(auto&c:bits)c=al.variable();
 struct Frame{Regs before;u condition,enclosing;};std::vector<Frame> stack;u guard=1;
 const auto clean=[&](u k){if(q[k])return false;for(const auto& f:stack)if(f.before[k])return false;return true;};
 FILE* out=fopen(argv[4],"wb+");assert(out);fwrite("QECCOPS1",8,1,out);l written=0;fwrite(&written,8,1,out);
 long migrations=0,swaps=0;auto emit=[&](const Gate&g){fwrite(&g,sizeof g,1,out);++written;};
 auto relocate=[&](u index,u pa,u pb){
   if(pa==pb)return;assert(pa<cap&&pb<cap);emit({10,L,pa,pb,L,L,L});++swaps;
   std::swap(logical[pa],logical[pb]);phys[logical[pa]]=pa;phys[logical[pb]]=pb;
 };
 for(u i=0;i<prog.size();i++){
   Gate g=prog[i];const auto require=[&](u w){
    if(phys[w]!=U)return;
    assert(clean(w));u best=U;
    for(u v=0;v<1260;v++){
     if(phys[v]==U||v==g.t||v==g.a||v==g.b||!clean(v))continue;
     if(best==U||touch[best]<touch[v])best=v;
    }
    if(best==U){std::cerr<<"NO_FREE modified_op="<<i<<" gate="<<g.k<<" request="<<w<<" guard_depth="<<stack.size()<<" cap="<<cap<<" migrations="<<migrations<<"\n";throw std::runtime_error("no proved zero donor");}
    auto id=phys[best];logical[id]=w;phys[best]=U;phys[w]=id;++migrations;
   };
   if(i==prog.size()-96){
    assert(stack.empty());for(u v=0;v<512;v++)require(v);
    for(u v=0;v<512;v++)relocate(i,v,phys[v]);
   }
   Gate physical=g;for(l* z:{&physical.b,&physical.a,&physical.t})if(*z!=L){require(*z);*z=phys[*z];}
   if(g.k==2&&g.t!=L)assert(g.t==physical.t);emit(physical);
   u k=0;for(l z:{g.b,g.a,g.t}){if(z!=L)touch[z]=next[i][k];++k;}
   u local=(g.cond==L?1:bits.at(g.cond)),act=al.aa(guard,local);
   switch(g.k){
    case 3:bits[g.bt]=al.xx(bits[g.bt],act);break;
    case 4:case 5:bits[g.bt]=al.mux(act,bits[g.bt],g.k==5);break;
    case 6:q[g.t]=al.xx(q[g.t],local);break;
    case 8:q[g.t]=al.xx(q[g.t],al.aa(local,q[g.a]));break;
    case 10:{auto z=al.aa(local,al.xx(q[g.a],q[g.t]));q[g.a]=al.xx(q[g.a],z);q[g.t]=al.xx(q[g.t],z);break;}
    case 12:bits[g.bt]=al.mux(act,bits[g.bt],al.variable());[[fallthrough]];
    case 11:q[g.t]=al.mux(local,q[g.t],0);break;
    case 13:q[g.t]=al.xx(q[g.t],al.aa(local,al.aa(q[g.a],q[g.b])));break;
    case 15:stack.push_back({q,local,guard});guard=act;break;
    case 16:{auto f=stack.back();stack.pop_back();guard=f.enclosing;for(u v=0;v<q.size();v++)if(f.before[v]!=q[v])q[v]=al.mux(f.condition,f.before[v],q[v]);break;}
    default:break;
   }
 }
 assert(stack.empty());for(u w=0;w<512;w++)assert(phys[w]==w);
 fseek(out,8,SEEK_SET);fwrite(&written,8,1,out);fclose(out);
 std::cout<<"peak_cap="<<cap<<" windows="<<edits.size()<<" migrations="<<migrations<<" final_swaps="<<swaps<<" ops="<<written<<"\n";
}
