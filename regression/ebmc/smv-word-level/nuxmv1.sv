module main(input clk, input rst, input a, input [2:0] i, input [7:0] d,
            input [1:0] s);
  reg q, b, c;
  reg [7:0] mem[0:3];
  reg [7:0] r;
  always @(posedge clk) begin
    q <= rst ? 1'b0 : a;    // typecast of a constant to bool
    c <= |d;                // reduction
    mem[s] <= d;            // array update
    b <= d[i];              // bit select with a variable index
    r <= mem[s] >>> i;      // read and shift
  end
  p0: assert property (@(posedge clk) rst |=> !q);
  // the read sees the value written two cycles earlier
  p1: assert property (@(posedge clk)
    ##2 (s == $past(s) && i == 0) |=> r == $past(d, 2));
endmodule
