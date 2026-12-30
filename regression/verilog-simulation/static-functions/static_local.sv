// The design of regression/verilog-rtl/static-functions/static_local.sv,
// with a testbench that prints what static_local.stim prints there.
// The locals of a static function are static (6.21, 13.4.2): 'k' keeps
// its value between calls; the initializer of 'm' is executed once, at
// time 0, not at each call.  A local declared automatic in a static
// function, and the locals of an automatic function, are fresh at each
// call.  A constant function call (13.4.3) does not see the values of
// previous calls.
// Expected:
// - f1.k: two calls per edge (y1, then y5): y1 = 1, 3; y5 = 2, 4;
// - f2.m starts at 10: y2 = 11, 12;
// - y3 = f3(2) = 1 + 2 = 3 and y4 = f4() = 1 at each call (automatic);
// - q = Q1 + Q2 = 1 + 1 = 2 (each constant function call starts with
//   c = 0).
module static_local(input logic clk, output bit [3:0] y1, y2, y3, y4, y5, output int q);
  function bit [3:0] f1(); static bit [3:0] k; k++; return k; endfunction
  function bit [3:0] f2(); static bit [3:0] m = 4'd10; m = m + 4'd1; return m; endfunction
  function bit [3:0] f3(input bit [3:0] a);
    automatic bit [3:0] t;
    t++;
    return t + a;
  endfunction
  function automatic bit [3:0] f4();
    bit [3:0] b;
    b++;
    return b;
  endfunction
  function int fc(); static int c; c++; return c; endfunction
  localparam int Q1 = fc(), Q2 = fc();
  assign q = Q1 + Q2;
  always @(posedge clk) begin
    y1 <= f1();
    y2 <= f2();
    y3 <= f3(4'd2);
    y4 <= f4();
    begin : blk
      static bit [3:0] s;
      s = f1();
      y5 <= s;
    end
  end
endmodule

module static_local_tb;
  logic clk;
  bit [3:0] y1, y2, y3, y4, y5;
  int q;
  static_local dut(.clk, .y1, .y2, .y3, .y4, .y5, .q);
  initial begin
    clk = 0;
    #1 $display("y1=%b y2=%b y3=%b y4=%b y5=%b q=%b f1.k=%b f2.m=%b",
                y1, y2, y3, y4, y5, q, dut.f1.k, dut.f2.m);
    repeat (2) begin
      clk = 1;
      #1 $display("y1=%b y2=%b y3=%b y4=%b y5=%b f1.k=%b f2.m=%b",
                  y1, y2, y3, y4, y5, dut.f1.k, dut.f2.m);
      clk = 0;
      #1;
    end
  end
endmodule
