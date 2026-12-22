// Several drivers of parts of vector nets (6.6, 28.11): a wire whose bits
// are driven by continuous assignments with different strengths and ranges,
// wor and wand vectors with partial drivers, tri1 and tri0 vectors driven on
// some bits, an output port with weak strength against a bufif1 on one bit;
// the strengths are printed with %v (21.2.1.4).
module drv(output [3:0] o, input [3:0] i);
  assign (weak0, weak1) o = i;
endmodule
module tb;
  logic [3:0] a, b, c;
  logic en;
  wire [7:0] w;
  wor [3:0] wo;
  wand [3:0] wa;
  tri1 [3:0] t1;
  tri0 [3:0] t0;
  wire [3:0] m;
  // drivers of parts of a vector net, with strengths (6.6, 28.11)
  assign w[3:0] = a;
  assign (pull0, pull1) w[5:2] = b;
  assign (weak0, weak1) w = {c, c};
  assign w[7] = en ? 1'bz : a[0];
  assign wo = a;
  assign wo[1:0] = b[1:0];
  assign wa = a;
  assign wa[3:2] = b[3:2];
  assign t1[1:0] = en ? a[1:0] : 2'bzz;
  assign t0[3:2] = en ? a[3:2] : 2'bzz;
  drv d1 (m, a);
  bufif1 (m[0], b[0], en);
  initial begin
    a = 4'b1010; b = 4'b0110; c = 4'b0001; en = 0;
    #1 $display("%b %b %b %b %b %b", w, wo, wa, t1, t0, m);
    $display("%v %v %v %v %v %v %v %v", w[7], w[6], w[5], w[4], w[3], w[2], w[1], w[0]);
    $display("%v %v %v %v", m[3], m[0], t1[3], t0[0]);
    en = 1; a = 4'b0101;
    #1 $display("%b %b %b %b %b %b", w, wo, wa, t1, t0, m);
    $display("%v %v %v %v %v %v %v %v", w[7], w[6], w[5], w[4], w[3], w[2], w[1], w[0]);
    $display("%v %v %v %v", m[3], m[0], t1[3], t0[0]);
    a = 4'bx01z; c = 4'b1111;
    #1 $display("%b %b %b %b %b %b", w, wo, wa, t1, t0, m);
    $display("%v %v %v %v %v %v %v %v", w[7], w[6], w[5], w[4], w[3], w[2], w[1], w[0]);
  end
endmodule
