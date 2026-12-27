module main;
  parameter int unsigned N = 4;
  wire [7:0] a, b, c, d;

  // The last assignment to the genvar is -1 in all of these.
  for (genvar i = 3; i >= 0; i--) begin : g_a
    assign a[i] = 1;
  end
  for (genvar j = N-1; j < N; j--) begin : g_b
    assign b[j] = 1;
  end
  for (genvar k = 3; k != -1; k--) begin : g_c
    assign c[k] = 1;
  end
  for (genvar l = 3; l + 1 > 0; l--) begin : g_d
    assign d[l] = 1;
  end

  // The index of a block may be negative as well.
  for (genvar m = -1; m < 1; m++) begin : g_e
    p: assert final (m == -1 || m == 0);
  end

  pa: assert final (a[3:0] == 4'hf);
  pb: assert final (b[3:0] == 4'hf);
  pc: assert final (c[3:0] == 4'hf);
  pd: assert final (d[3:0] == 4'hf);
endmodule
