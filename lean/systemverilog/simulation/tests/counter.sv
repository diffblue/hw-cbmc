// A counter with a clock generator, a synchronous reset, and $display.
module counter #(parameter W = 4) (input logic clk, input logic rst, output logic [W-1:0] q);
  always_ff @(posedge clk)
    if (rst) q <= '0;
    else q <= q + 1'b1;
endmodule

module tb;
  logic clk = 0;
  logic rst;
  logic [3:0] q;

  counter c (.clk(clk), .rst(rst), .q(q));

  always #5 clk = ~clk;

  initial begin
    rst = 1;
    @(posedge clk);
    #1 rst = 0;
    repeat (18) begin
      @(posedge clk);
      #1 $display("t=%0t q=%0d (%b, %h)", $time, q, q, q);
    end
    $finish;
  end
endmodule
