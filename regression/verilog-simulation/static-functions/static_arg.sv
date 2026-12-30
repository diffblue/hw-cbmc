// The design of regression/verilog-rtl/static-functions/static_arg.sv,
// with a testbench that prints what static_arg.stim prints there.
// The formals of a static task or function are static variables (13.3.2,
// 13.4.2).  An input is written by every call before the body runs.  An
// output is not written when the call starts: 'acc.o' keeps the value of
// the previous call, here also of the call in the other branch, and is
// copied out to the actual at the end.
// Expected: acc.o accumulates over the calls in both branches: edge 1
// (sel = 1) o = 0 + 1 = 1 = s; edge 2 (sel = 0) o = 1 + 2 = 3 = r; edge 3
// (sel = 1) o = 3 + 1 = 4 = s.  w = twice(s) = 2 * s, with the new value
// of s (copied out by a blocking assignment): 2, 2, 8.
module static_arg(input logic clk, input logic sel, output bit [3:0] s, r, w);
  task acc(input bit [3:0] d, output bit [3:0] o);
    o = o + d;
  endtask
  function bit [3:0] twice(input bit [3:0] a);
    a = a + a;
    return a;
  endfunction
  always @(posedge clk) begin
    if (sel) acc(4'd1, s);
    else acc(4'd2, r);
    w <= twice(s);
  end
endmodule

module static_arg_tb;
  logic clk, sel;
  bit [3:0] s, r, w;
  static_arg dut(.clk, .sel, .s, .r, .w);
  initial begin
    clk = 0;
    sel = 1;
    #1 $display("s=%b r=%b w=%b acc.o=%b", s, r, w, dut.acc.o);
    clk = 1;
    #1 $display("s=%b r=%b w=%b acc.o=%b", s, r, w, dut.acc.o);
    clk = 0;
    sel = 0;
    #1 clk = 1;
    #1 $display("s=%b r=%b w=%b acc.o=%b", s, r, w, dut.acc.o);
    clk = 0;
    sel = 1;
    #1 clk = 1;
    #1 $display("s=%b r=%b w=%b acc.o=%b", s, r, w, dut.acc.o);
  end
endmodule
