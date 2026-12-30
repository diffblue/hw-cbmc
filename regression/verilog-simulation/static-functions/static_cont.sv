// The design of regression/verilog-rtl/static-functions/static_cont.sv,
// with a testbench that prints what static_cont.stim prints there.
// A static function whose result variable every call writes bit by bit
// before it is read, called from a continuous assignment and a procedure.
// Expected: a = 0001: y = rev(0001) = 1000; after the edge
// z = rev(0010) = 0100.  a = 0110: y = 0110; after the edge
// z = rev(0111) = 1110.
module static_cont(input logic clk, input bit [3:0] a, output bit [3:0] y, z);
  function bit [3:0] rev(input bit [3:0] v);
    for (int i = 0; i < 4; i++) rev[i] = v[3 - i];
  endfunction
  assign y = rev(a);
  always_ff @(posedge clk) z <= rev(a + 4'd1);
endmodule

module static_cont_tb;
  logic clk;
  bit [3:0] a, y, z;
  static_cont dut(.clk, .a, .y, .z);
  initial begin
    clk = 0;
    a = 4'b0001;
    #1 $display("y=%b", y);
    clk = 1;
    #1 $display("z=%b", z);
    clk = 0;
    a = 4'b0110;
    #1 $display("y=%b", y);
    clk = 1;
    #1 $display("z=%b", z);
  end
endmodule
