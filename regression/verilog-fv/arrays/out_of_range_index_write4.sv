module main(input clk, input we, input [2:0] addr, input [7:0] d,
            input [2:0] raddr, output [7:0] q);

  // An unpacked array whose declared range does not cover every value of
  // the 3-bit index of the write: index 0 is out of range. Per 1800-2017
  // 7.4.6, the write then performs no operation.
  reg [7:0] mem [7:1];

  always @(posedge clk)
    if(we) mem[addr] <= d;

  assign q = mem[raddr];

endmodule
