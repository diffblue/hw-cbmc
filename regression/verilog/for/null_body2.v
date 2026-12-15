// A for loop with a null body in Verilog 1364-2005 mode.
// 1800-2017 A.6.8 permits a statement_or_null as the body of a loop;
// this is also accepted for 1364-2005.
module main(input clk);
  integer i;
  reg [7:0] r;
  initial r = 5;
  always @(posedge clk) begin
    for(i = 0; i < 5; i = i + 1) ;
    r = i;
  end
endmodule
