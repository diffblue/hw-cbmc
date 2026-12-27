// `default_nettype (22.8): implicit nets (6.10) and ports without a net
// type (23.2.2.3) get the default net type.
`default_nettype wand
module wsub(input a, b, output y);
  assign y = a;   // y is a wand port: both drivers are resolved
  assign y = b;
endmodule
module nsub(p, q);
  input p;
  output q;
  assign q = p;
  assign q = 1'b0;   // q is a wand port: always 0
endmodule
`default_nettype wor
module top;
  reg a, b;
  assign w = a;       // implicit wor net
  assign w = b;
  or g(v, a, b);
  wand c, d;
  wsub s(.a(a), .b(b), .y(c));
  nsub n(a, d);
  if (1) begin : blk
    assign u = a;     // implicit wor net in a generate block
    assign u = b;
  end
  initial begin
    $display("a b : w v c d u");
    a = 0; b = 0; #1 $display("%b %b : %b %b %b %b %b", a, b, w, v, c, d, blk.u);
    a = 1; b = 0; #1 $display("%b %b : %b %b %b %b %b", a, b, w, v, c, d, blk.u);
    a = 0; b = 1; #1 $display("%b %b : %b %b %b %b %b", a, b, w, v, c, d, blk.u);
    a = 1; b = 1; #1 $display("%b %b : %b %b %b %b %b", a, b, w, v, c, d, blk.u);
  end
endmodule
`resetall
`default_nettype tri1
module pull;
  bufif1 b1(t, 1'b0, 1'b0);   // t: implicit tri1 net, undriven: 1
  initial #10 $display("tri1: %b", t);
endmodule
