// tri0, tri1, pullup and pulldown give the bits that nothing drives
// (6.6.5, 28.10); nested concatenations declare implicit nets (6.10); an
// inout port of the top module that is not driven is an input; a nettype
// without a resolution function is a net (6.6.7).
module nets_pull(input logic [3:0] a, b, output tri1 [3:0] p, output tri0 q,
                 output wire [1:0] w, output wire [3:0] s, output wire k,
                 inout wire io, output wire o);
  nettype logic [3:0] word;
  word n;
  assign n = a ^ b;
  assign p[1] = n[0];
  pullup (w[1]);
  pulldown (w[0]);
  assign {{carry}, s} = a + b;
  assign k = carry;
  assign o = io;
endmodule
