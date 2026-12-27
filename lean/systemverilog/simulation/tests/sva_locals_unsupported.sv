// local variables of sequences and properties (16.10) and sequence
// match items (16.11) are not simulated: the assertions are ignored
module top;
  logic clk = 0, valid = 1;
  logic [7:0] in = 0, out = 0;
  always #5 clk = ~clk;
  always @(posedge clk) begin in <= in + 1; out <= in + 4; end
  property prop;
    int x;
    @(posedge clk) (valid, x = in) |-> ##1 (out == x + 4);
  endproperty
  assert property (prop);
  assert property (@(posedge clk) (valid, $display("match")) |-> valid);
  initial begin $display("start"); #30 $finish; end
endmodule
