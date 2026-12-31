module main(input clk, input [7:0] d);
  reg [7:0] mem[0:3];
  reg q;
  always @(posedge clk) begin
    mem[0] <= d;           // the next state of mem is an array literal
    mem[2] <= mem[3];
    q <= mem[1][0];
  end
  p0: assert property (@(posedge clk) ##1 mem[0] == $past(d));
  p1: assert property (@(posedge clk) ##1 mem[1] == $past(mem[1]));
endmodule
