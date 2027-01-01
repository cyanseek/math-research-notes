// Build the hypergraph from triples and explore a new index at each node.
#include <algorithm>
#include <bit>
#include <cstdint>

#include <iostream>
#include <stdexcept>

using Mask=std::uint64_t;
constexpr Mask bit(unsigned x){return Mask{1}<<x;}
struct Audit {
  Mask color[4]{}, forbidden[4]{}, completes[64][64]{};
  unsigned value[64]{};
  std::uint64_t nodes=0;
  explicit Audit(unsigned d){
    for(unsigned x=1;3*x<=d;++x){
      for(unsigned y=x;2*x+y<=d;++y){
        unsigned z=x+y;
        if(x==y){
          completes[x][x]|=bit(z);
          completes[z][z]|=bit(x);
        }else{
          completes[x][y]|=bit(z);
          completes[y][x]|=bit(z);
          completes[x][z]|=bit(y);
          completes[z][x]|=bit(y);
          completes[y][z]|=bit(x);
          completes[z][y]|=bit(x);
        }
      }
    }
  }
  bool dfs(Mask todo,unsigned used){
    ++nodes;
    if(todo==0)return true;
    // First look for a conflict, then an index forbidden in three or two colors.
    auto [a,b,c,d]=forbidden;
    if(todo&a&b&c&d) return false;
    Mask active=todo&((a&b&(c|d))|(c&d&(a|b)));
    if(!active)active=todo&((a&b)|(c&d)|((a|b)&(c|d)));
    if(!active)active=todo;
    unsigned x=std::countr_zero(active);
    for(unsigned j=0;j<4&&j<=used;++j){
      if(forbidden[j]&bit(x))continue;
      Mask old=forbidden[j];
      color[j]|=bit(x);
      for(Mask m=color[j];m;m&=m-1)forbidden[j]|=completes[x][std::countr_zero(m)];
      value[x]=j+1;
      if(dfs(todo^bit(x),std::max(j+1,used)))return true;
      forbidden[j]=old;
      color[j]^=bit(x);
    }
    return false;
  }
};
int main(){
  for(unsigned d:{61,62}){
    Audit a(d);
    bool yes=a.dfs(bit(d)-2,0);
    if(yes){
      for(unsigned x=1;x<d;x++){
        std::cout << a.value[x];
        for(unsigned y=x;2*x+y<=d;y++)
          if(a.value[x]==a.value[y]&&a.value[x]==a.value[x+y])
            throw std::logic_error("bad witness");
      }
      std::cout<<'\n';
    }
    std::cout<<"D="<<d<<" valid coloring="<<yes<<" calls="<<a.nodes<<std::endl;
    if(yes!=(d==61))return 1;
  }
}
