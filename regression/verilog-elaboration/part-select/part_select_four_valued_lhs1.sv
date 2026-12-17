module main(input clk, input [3:0] a, input [1:0] i);

  // Values with x and z bits that are assigned to a part-select of a
  // four-valued variable or net (1800-2017 11.5.1). The variables and
  // nets are modelled two-valued; only the known bits are checked.
  logic [7:0] b, n, y;
  wire [7:0] w;

  // blocking assignments
  always_comb begin
    b = 8'b0;
    b[3:0] = 4'b1x0z;
    b[7 -: 2] = {a[0], 1'bx};
  end

  // nonblocking assignments
  always_ff @(posedge clk) begin
    n[4 +: 4] <= 4'b1x0z;
    n[3:0] <= a;
  end

  // continuous assignments
  assign w[3:0] = 4'b1x0z;
  assign w[7:4] = a;

  // a part-select with a variable base
  always_comb begin
    y = 8'b0;
    y[i[0]*4 +: 4] = 4'b1x0z;
  end

  p0: assert property (@(posedge clk) b[3] && !b[1] && b[5:4] == 0);
  p1: assert property (@(posedge clk) b[7] == a[0]);
  p2: assert property (@(posedge clk) ##1 n[7] && !n[5] && n[3:0] == $past(a));
  p3: assert property (@(posedge clk) w[3] && !w[1] && w[7:4] == a);
  p4: assert property (@(posedge clk)
    i[0] ? y[7] && !y[5] && y[3:0] == 0 : y[3] && !y[1] && y[7:4] == 0);
  n0: assert property (@(posedge clk) b[3:0] == 0);

endmodule
