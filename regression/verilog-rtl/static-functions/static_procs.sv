// Static functions whose static variables every call writes before it
// reads them (the formals, and the result on all paths of the call, also
// with an early return or in a loop with break) are called from a
// continuous assignment and from several procedures: the variables are
// temporaries (their values between calls are never read), so the calls
// need no signals and do not drive anything.
module static_procs(input logic clk, input bit [3:0] a, b, output bit [3:0] y1, y2, y3, y4);
  function bit [3:0] inc(input bit [3:0] v); inc = v + 4'd1; endfunction
  function bit [3:0] sat(input bit [3:0] v);
    if (v > 4'd12) return 4'd12;
    return v;
  endfunction
  assign y1 = inc(a);
  always_ff @(posedge clk) y2 <= inc(b);
  always_comb begin
    y3 = 4'd0;
    for (int i = 0; i < 4; i++) begin
      if (a[i]) break;
      y3 = inc(y3);
    end
  end
  always_comb y4 = sat(a + b);
endmodule
