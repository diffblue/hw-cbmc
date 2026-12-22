module main(input clk, input [3:0] addr, input [7:0] data);

  reg [7:0] mem [0:15];
  reg [3:0] cnt;

  initial cnt = 0;

  always @(posedge clk) begin
    cnt <= cnt + 1;
    mem[addr] <= data;
    if(cnt == 2) mem[5] <= 8'd42;
  end

  // holds
  p0: assert property (@(posedge clk) cnt == 3 -> mem[5] == 8'd42);

  // fails at depth 1
  p1: assert property (@(posedge clk) cnt == 1 -> mem[addr] != data);

endmodule
