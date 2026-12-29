// Covergroups: cross set expressions and the types CrossValType and
// CrossQueueType of a cross (19.6.1.3, 19.6.1.4).
module top;
  int a;
  logic [7:0] b;
  bit [1:0] c, d;

  // 19.6.1.4: the bin tuples of one are <x[1],y[2]>, <x[3],y[4]> and
  // <x[5],y[6]>; the type of the literal is the CrossQueueType of the
  // cross.
  covergroup cg with function sample();
    coverpoint a { bins x[] = {[0:10]}; }
    coverpoint b { bins y[] = {[0:20]}; }
    aXb : cross a, b
    {
      bins one = '{ '{1,2}, '{3,4}, '{5,6} };
    }
  endgroup

  // 19.6.1.3: CrossValType is a structure with a member for each
  // coverpoint of the cross, CrossQueueType a queue of it; a set of
  // another type needs a cast.  19.6.1.4: matches gives the number of
  // value tuples of a bin tuple that are in the set (by default one; $:
  // all of them).
  typedef struct { bit [1:0] u; bit [1:0] v; } pair_t;
  localparam pair_t P[2] = '{ '{0, 1}, '{2, 3} };
  covergroup sets (int k, pair_t q[$]) with function sample();
    cc : coverpoint c { bins lo = {[0:1]}; bins hi = {[2:3]}; }
    cd : coverpoint d;
    x : cross cc, cd
    {
      // <lo,auto[0]> has (0,0) and (1,0); <hi,auto[1]> has (2,1) only
      bins two = '{ '{0,0}, '{1,0}, '{2,1}, '{0,0} } matches 2;
      // <hi,auto[3]> has both of its value tuples, <lo,auto[3]> one
      bins all = CrossQueueType'{ '{2,3}, '{3,3}, '{0,3} } matches $;
      // an argument of the covergroup: <lo,auto[1]>
      bins arg = '{ CrossValType'{cc: k, cd: k} };
      // sets of another type: <lo,auto[2]>; <lo,auto[1]> and <hi,auto[3]>
      bins fromq = CrossQueueType'(q);
      bins fromp = CrossQueueType'(P);
      ignore_bins ig = '{ '{3,0} } || binsof(cc.hi) && binsof(cd) intersect {2};
    }
  endgroup

  cg g = new;
  pair_t qq[$] = '{ '{1, 2} };
  sets s = new(1, qq);
  int covered, total;
  real r;

  initial begin
    r = g.aXb.get_inst_coverage(covered, total);
    $display("aXb: %0d bins", total);       // one and 231 - 3 automatic bins
    a = 1; b = 2; g.sample();               // one
    a = 3; b = 4; g.sample();               // one
    a = 5; b = 6; g.sample();               // one
    a = 5; b = 5; g.sample();               // <x[5],y[5]>
    a = 2; b = 1; g.sample();               // <x[2],y[1]>
    c = 1; d = 0; s.sample();               // two
    c = 3; d = 3; s.sample();               // all, fromp
    c = 0; d = 3; s.sample();               // an automatic bin
    c = 1; d = 1; s.sample();               // arg, fromp
    c = 0; d = 2; s.sample();               // fromq
    c = 2; d = 0; s.sample();               // ignored
  end
endmodule
