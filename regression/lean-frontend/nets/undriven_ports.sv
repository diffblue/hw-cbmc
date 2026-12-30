// A port that is a net and the net that it is connected to are the same
// net (23.3.3.7): the bits without a driver in the instance have the value
// of the connected net, also inside of the instance.
module child(output [1:0] o, input [1:0] i);
  p: assert final (o == i);
endmodule
module partial(output [1:0] o, input [1:0] i, input d);
  assign o[0] = d;
  p: assert final (o == i);
endmodule
module mid(output [1:0] o, input [1:0] i);
  child c(o, i);
  p: assert final (o == i);
endmodule
module main(input d);
  // no driver
  wire [1:0] w0;
  child c0(w0, w0);
  wire [1:0] w1;
  partial c1(w1, w1, d);
  // several instances that do not drive the net
  wire [1:0] w2;
  child c2a(w2, w2), c2b(w2, w2);
  wire [1:0] w3;
  mid c3(w3, w3);
  // a driver in the module, or in another instance
  wire [1:0] w4;
  assign w4 = {d, !d};
  child c4(w4, w4);
  wire [1:0] w5;
  partial c5a(w5, w5, d);
  child c5b(w5, w5);
  // a concatenation
  wire w6, w7;
  child c6({w6, w7}, {w6, w7});
  // pull values
  tri1 [1:0] t1;
  mid c7(t1, t1);
  tri0 [1:0] t0;
  partial c8(t0, t0, d);
  // the undriven bits are not constant
  p0: assert final (w0 == 0);
endmodule
