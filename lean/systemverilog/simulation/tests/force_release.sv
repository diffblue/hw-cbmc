// Procedural continuous assignments (10.6): the assign/deassign flip-flop of
// 10.6.1, the force/release example of 10.6.2, and forcing bits of a vector
// net and a variable.
module dff (q, d, clear, preset, clock);
  output q; input d, clear, preset, clock;
  logic q;
  always @(clear or preset)
    if (!clear) assign q = 0;
    else if (!preset) assign q = 1;
    else deassign q;
  always @(posedge clock) q = d;
endmodule
module test;
  logic a, b, c, d;
  wire e;
  and and1 (e, a, b, c);
  initial begin
    $monitor("%d d=%b,e=%b", $stime, d, e);
    assign d = a & b & c;
    a = 1;
    b = 0;
    c = 1;
    #10;
    force d = (a | b | c);
    force e = (a | b | c);
    #10;
    release d;
    release e;
  end
endmodule
module top;
  logic d, clear, preset, clock;
  wire q;
  dff f (q, d, clear, preset, clock);
  logic [3:0] a;
  wire [3:0] w;
  logic [3:0] v;
  assign w = a;
  test t ();
  initial begin
    d = 0; clear = 1; preset = 1; clock = 0; a = 4'b0000; v = 4'b0000;
    #30;
    #1 clock = 1; #1 $display("%0t q=%b", $time, q);
    #1 clear = 0; #1 $display("%0t q=%b (cleared)", $time, q);
    #1 d = 1; clock = 0; #1 clock = 1; #1 $display("%0t q=%b (clock ignored)", $time, q);
    #1 clear = 1; preset = 0; #1 $display("%0t q=%b (preset)", $time, q);
    #1 preset = 1; #1 $display("%0t q=%b (deassigned, keeps its value)", $time, q);
    #1 d = 0; clock = 0; #1 clock = 1; #1 $display("%0t q=%b", $time, q);
    force w[2:1] = 2'b11;
    force v = 4'b1111;
    #1 $display("%0t w=%b v=%b", $time, w, v);
    a = 4'b1001; v = 4'b0110;
    #1 $display("%0t w=%b v=%b", $time, w, v);
    release w[2:1];
    release v;
    #1 $display("%0t w=%b v=%b (v keeps the forced value)", $time, w, v);
  end
endmodule
