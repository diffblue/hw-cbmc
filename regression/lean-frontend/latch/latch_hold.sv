// A latch that is enabled in the initial state only. The Lean front end
// keeps the value of a closed latch; in an always @(*), the Verilog front
// end makes it non-deterministic (a deviation, see
// lean/systemverilog/bridge/README.md).
module main(input clk);
  reg en;
  initial en = 1;
  always @(posedge clk) en <= 0;

  reg [7:0] l;
  always @(*)
    if(en)
      l = 8'd5;
endmodule
