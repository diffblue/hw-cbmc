// A foreach (12.7.3) that runs more iterations than the loop budget of a
// procedure is reported, not cut short silently.
module err_foreach(output logic [31:0] n);
  always_comb begin
    bit [511:0][512:0] m;
    n = 0;
    foreach (m[i, j]) n = n + 1;
  end
endmodule
