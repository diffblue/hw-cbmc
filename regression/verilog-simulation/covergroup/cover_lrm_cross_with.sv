// Covergroups: the example of 19.6.1.2 (with and matches in the bins
// selections of a cross).
module top;
  logic [0:7] a, b;
  parameter [0:7] mask = 8'h0f;

  // a: 128 bins low[v] and the bin high; b: a bin two[v] for each even
  // value and a bin three[v] for each value divisible by 3.
  // apple: the bin tuples for which a+b < 257 for at least 127 value
  //   tuples: <high,two[0]>, <high,two[2]>, <high,three[0]>.
  // cherry: the bin tuples of a bin of b and a bin of a.low, each with a
  //   value from 0 to 50, with a value tuple where a == b: <low[v],two[v]>
  //   for the 26 even v, <low[v],three[v]> for the 17 multiples of 3.
  // plum: the bin tuples with a bin two[v], v > 12 (121 x 129), or with a
  //   bin of a.low and a & b & mask != 0.
  covergroup cg with function sample();
    coverpoint a
    {
      bins low[] = {[0:127]};
      bins high = {[128:255]};
    }
    coverpoint b
    {
      bins two[] = b with (item % 2 == 0);
      bins three[] = b with (item % 3 == 0);
    }
    X: cross a,b
    {
      bins apple = X with (a+b < 257) matches 127;
      bins cherry = ( binsof(b) intersect {[0:50]}
                   && binsof(a.low) intersect {[0:50]}) with (a==b) ;
      bins plum = binsof(b.two) with (b > 12)
               || binsof(a.low) with (a & b & mask);
      // matches $: all value tuples; matches binds tighter than &&
      // (A.10, footnote 24): <high,two[0]> and <high,two[2]>
      bins all = X with (a + b < 258) matches $ && binsof(a.high) && binsof(b.two);
    }
  endgroup

  cg g = new;
  int covered, total;
  real r;

  initial begin
    r = g.X.get_inst_coverage(covered, total);
    $display("X: %0d bins", total);
    a = 200; b = 0; g.sample();     // <high,two[0]>, <high,three[0]>: apple, all
    a = 200; b = 2; g.sample();     // <high,two[2]>: apple, all
    a = 200; b = 4; g.sample();     // <high,two[4]>: an automatic bin
    a = 6; b = 6; g.sample();       // <low[6],two[6]>, <low[6],three[6]>: cherry, plum
    a = 0; b = 14; g.sample();      // <low[0],two[14]>: plum
    a = 0; b = 3; g.sample();       // <low[0],three[3]>: an automatic bin
  end
endmodule
