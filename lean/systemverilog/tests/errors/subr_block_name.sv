// 3.13: a named block and a task of the same module
module top;
  logic clk;
  always @(posedge clk) begin : t
  end
  task t; endtask
endmodule
