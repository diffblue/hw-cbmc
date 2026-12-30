// The design of regression/verilog-rtl/static-functions/static_ret.sv,
// with a testbench that prints what static_ret.stim prints there.
// The result variable of a static function (13.4.1, 13.4.2) is a static
// variable: it keeps its value between calls, also across clock cycles,
// and is shared by all calls (two per cycle here).  The initial procedure
// calls cnt2 once at time 0, so cnt2.cnt2 starts at 1.
// Expected: cnt is called twice per edge: cnt.cnt = 2, 4, 6 after the
// edges and x the value of the second call; cnt2 once per edge: z = 2,
// 3, 4.
module static_ret(input logic clk, output bit [3:0] x, z);
  function bit [3:0] cnt(); cnt++; endfunction
  function bit [3:0] cnt2(); cnt2 = cnt2 + 4'd1; endfunction
  initial void'(cnt2());
  always @(posedge clk) begin
    void'(cnt());
    x <= cnt();
    z <= cnt2();
  end
endmodule

module static_ret_tb;
  logic clk;
  bit [3:0] x, z;
  static_ret dut(.clk, .x, .z);
  initial begin
    clk = 0;
    #1 $display("x=%b z=%b cnt.cnt=%b cnt2.cnt2=%b", x, z, dut.cnt.cnt, dut.cnt2.cnt2);
    repeat (3) begin
      clk = 1;
      #1 $display("x=%b z=%b cnt.cnt=%b cnt2.cnt2=%b", x, z, dut.cnt.cnt, dut.cnt2.cnt2);
      clk = 0;
      #1;
    end
  end
endmodule
