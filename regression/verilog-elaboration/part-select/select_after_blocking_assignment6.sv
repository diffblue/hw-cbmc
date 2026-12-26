module main(input clk, input [15:0] b, input [1:0] i, j);

  // Selects with variable indices of packed and unpacked arrays that were
  // assigned earlier in the same block, and of the vectors therein
  // (1800-2017 7.4.5, 7.4.6).
  logic [4:1][11:8] descending;
  logic [1:4][0:3] ascending;
  struct packed { logic [8:5] f; logic [0:3] g; } unpacked [2:1];
  logic r_descending, r_ascending, r_f, r_g;

  always_comb begin
    descending = b;
    r_descending = descending[i + 3'd1][j + 4'd8];
  end

  always_comb begin
    ascending = b;
    r_ascending = ascending[i + 3'd1][j];
  end

  always_comb begin
    unpacked[1] = b[7:0];
    unpacked[2] = b[15:8];
    r_f = unpacked[i[0] + 2'd1].f[j + 5];
    r_g = unpacked[i[0] + 2'd1].g[j];
  end

  p0: assert property (@(posedge clk) r_descending == b[4 * i + j]);
  p1: assert property (@(posedge clk) r_ascending == b[15 - 4 * i - j]);
  p2: assert property (@(posedge clk) r_f == b[8 * i[0] + 4 + j]);
  p3: assert property (@(posedge clk) r_g == b[8 * i[0] + 3 - j]);
  p4: assert property (@(posedge clk) r_ascending == b[4 * i + j]);

endmodule
