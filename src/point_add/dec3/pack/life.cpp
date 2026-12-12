#include <sys/stat.h>
#include <sys/mman.h>
#include <fcntl.h>
#include <unistd.h>
#include <cstdio>
#include <cassert>
#include <cstdint>
#include <vector>
#include <algorithm>
using u=uint32_t;using l=uint64_t;
constexpr u U=UINT32_MAX;constexpr l L=UINT64_MAX;
struct File{size_t size;const char* data;File(const char*name){int f=open(name,O_RDONLY);assert(f>=0);struct stat st;assert(!fstat(f,&st));size=st.st_size;data=(const char*)mmap(NULL,size,PROT_READ,MAP_PRIVATE,f,0);assert(data!=(void*)-1);close(f);}};
struct Event{u op,q,sym,bit,tag;};
struct Gate{l k,b,a,t,bt,cond,reg;};
struct Life{u begin,op,end,stop,q,sym,bit,tag,first,last,firstkind,lastkind,firstt,lastt,nuses,uncond_reset;};
int main(){File ef("events.bin"),gf("emitted.raw");const Event* es=(const Event*)ef.data;u ne=ef.size/sizeof(Event),ng=(gf.size-16)/sizeof(Gate);
const Gate* gs=(const Gate*)(gf.data+16);assert(ef.size==ne*sizeof(Event)&&gf.size==16+ng*sizeof(Gate));
std::vector<Life> lfs;u live[2000];std::fill_n(live,2000,U);u e=0,depth=0;
for(u op=0;op<=ng;++op){while(e<ne && es[e].op==op){auto v=es[e++];if(v.sym==264 || v.sym==265)continue;assert(v.q<2000);
 if(v.tag){assert(live[v.q]==U);live[v.q]=lfs.size();lfs.push_back({e,op,ne+1,ng,v.q,v.sym,v.bit,v.tag-1,U,U,U,U,U,U,0,0});}
 else{assert(live[v.q]!=U);auto& a=lfs[live[v.q]];assert(a.sym==v.sym);a.end=e;a.stop=op;live[v.q]=U;}}
if(op==ng)break;auto g=gs[op];for(l q:{g.b,g.a,g.t})if(q!=L){assert(q<2000&&live[q]!=U);auto& a=lfs[live[q]];if(!a.nuses){a.first=op;a.firstkind=g.k;}a.nuses++;a.last=op;a.lastkind=g.k;a.uncond_reset=(g.k==11||g.k==12)&&g.cond==L&&depth==0;if(q==g.t){if(a.firstt==U)a.firstt=op;a.lastt=op;}}
if(g.k==15)++depth;if(g.k==16){assert(depth);--depth;}}
assert(e==ne&&!depth);FILE* o=fopen("life.bin","wb");assert(o);fwrite(lfs.data(),sizeof(Life),lfs.size(),o);fclose(o);printf("%zu lifetimes, %u events, %u ops\n",lfs.size(),ne,ng);}
