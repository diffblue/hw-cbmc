// foreach (12.7.3) and repeat (12.7.2) loops are unrolled.  foreach
// iterates over the dimensions of the array, each from its left to its
// right bound, the first dimension slowest; an omitted loop variable skips
// a dimension.  break and continue (12.8) depend on the data.
module loops(input logic clk, rst, input logic [7:0] a, input logic [2:0] k,
    output logic [3:0] ones, output logic [7:0] rev, output logic [7:0] lead,
    output logic [3:0] rows, output logic [11:0] order, output logic [7:0] pw,
    output logic [7:0] acc);
  logic [0:3][1:0] m;
  logic [2:0] u [1:0][0:1];
  assign m = a;
  always_comb begin
    ones = 0;
    foreach (a[i]) ones += 4'(a[i]);
    foreach (a[i]) rev[7 - i] = a[i];
    lead = 8;                   // index of the most significant 1, 8 if none
    foreach (a[i]) if (a[i]) begin lead = 8'(i); break; end
    rows = 0;                   // m[j] == 0, j = 0..3 (m[0] is a[7:6])
    foreach (m[j]) begin
      if (m[j] != 0) continue;
      rows[j] = 1'b1;
    end
  end
  // order of iteration of foreach (u[i, j]): (1,0) (1,1) (0,0) (0,1)
  always_comb begin
    int n;
    n = 0;
    foreach (u[i, j]) begin
      u[i][j] = 3'(n);
      n++;
    end
    order = {u[1][0], u[1][1], u[0][0], u[0][1]};
  end
  // repeat: a power of 3 by repeated multiplication, and an accumulator
  // that is clocked
  always_comb begin
    pw = 1;
    repeat (4) pw = pw * 8'd3;
  end
  always_ff @(posedge clk)
    if (rst) acc <= 0;
    else begin
      repeat (2) acc <= acc + a;    // the last nonblocking assignment wins
      repeat (3) begin
        if (k == 0) break;
        acc <= acc + {5'd0, k};
      end
    end
endmodule
