// Inertial delays (10.3.3, 28.16): a change of the right-hand side
// deschedules the pending propagation of another value, so pulses shorter
// than the delay are filtered; the delay is chosen by the new value
// (Table 28-9 for scalars: the smallest delay for x; 10.3.3 for vectors:
// the rise delay for x and for any nonzero value); drivers with a delay
// are x until their first propagation.
module m1;
  logic x = 0, en = 1;
  logic [3:0] a = 0;
  wire y, g, h, r, z;
  wire [3:0] q, qz;
  assign #10 y = x;          // a pulse shorter than 10 is filtered
  and #(3, 6) ga (g, x, en);  // rise 3, fall 6
  buf #4 gb (h, x);
  assign #(2, 5) r = x;      // rise 2, fall 5
  bufif1 #(2, 4, 7) gz (z, x, en);
  assign #(1, 3, 6) q = a;   // vector: rise/fall/turn-off
  assign #(4) qz = en ? a : 4'bz;
  initial begin
    $monitor("%0t x=%b en=%b y=%b g=%b h=%b r=%b z=%b a=%h q=%b qz=%b",
             $time, x, en, y, g, h, r, z, a, q, qz);
    #20 x = 1; #5 x = 0;           // 5-unit pulse
    #20 x = 1; #15 x = 0;          // 15-unit pulse
    #20 x = 1; #4 x = 0;           // shorter than the fall delay of r
    #20 x = 1'bx; #20 x = 1;
    #20 en = 0; #20 en = 1'bx; #20 en = 1;
    // 10.3.3: 5 to 3 is a rise (Icarus Verilog 13 uses the fall delay)
    #20 a = 4'h5; #2 a = 4'h0; #2 a = 4'h3; #20 a = 4'hx; #20 a = 0;
  end
endmodule
// a pulse as long as the delay passes (the propagation matures before the
// change at the same time); values that change twice before the delay
module m2;
  logic x = 0;
  logic [1:0] v = 0;
  wire y;
  wire [1:0] w;
  assign #5 y = x;
  assign #5 w = v;
  initial begin
    #400;
    $monitor("%0t x=%b y=%b v=%d w=%d", $time, x, y, v, w);
    #10 x = 1; #5 x = 0;
    #10 v = 1; #2 v = 2; #2 v = 1;
    #10 v = 3; #1 v = 2; #1 v = 3;
    #20 $finish;
  end
endmodule
// two delayed drivers of a wired net, a UDP and #0
primitive inv (o, i);
  output o; input i;
  table 0 : 1; 1 : 0; endtable
endprimitive
module m3;
  logic a = 0, b = 0;
  wor wo;
  assign #3 wo = a;
  assign #6 wo = b;
  wire u, z0;
  inv #(4, 2) ui (u, a);
  assign #0 z0 = a;
  initial begin
    #300;
    $monitor("%0t a=%b b=%b wo=%b u=%b z0=%b", $time, a, b, wo, u, z0);
    #10 a = 1; #2 a = 0; b = 1; #3 b = 0;
    #10 a = 1; #10 a = 0;
    #20;
  end
endmodule
