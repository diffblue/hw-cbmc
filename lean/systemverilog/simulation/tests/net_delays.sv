// Net delays (6.6, 10.3.3, 28.16): the delay of a net declaration without
// an assignment delays every change that a driver applies to the net (it
// is added to the delay of the driver, inertially); the delay of a net
// declaration assignment belongs to that continuous assignment.  Icarus
// Verilog 13 does not support net delays.
module drv (output o, input i);
  assign o = i;
endmodule
module m;
  logic x = 0;
  wire #10 w;              // net delay
  assign w = x;
  wire #3 v;
  assign #2 v = x;         // 2 + 3
  wire #(2, 6) n2;         // rise 2, fall 6
  not g (n2, x);
  wire #4 d = x;           // the delay of the declaration assignment
  wire #7 pw;              // driven through an output port
  drv u (pw, x);
  initial begin
    $monitor("%0t x=%b w=%b v=%b n2=%b d=%b pw=%b", $time, x, w, v, n2, d, pw);
    #20 x = 1; #5 x = 0;       // filtered by w, n2 and pw, not by v and d
    #20 x = 1; #15 x = 0;
    #30 $finish;
  end
endmodule
