// Functions and tasks are inlined; loops with constant bounds are unrolled
// (break and continue included).
module func(input logic [7:0] a, output logic [3:0] n, output logic [7:0] r, output logic [2:0] first);
  function automatic logic [3:0] popcount(input logic [7:0] x);
    popcount = 0;
    for (int i = 0; i < 8; i++) popcount += x[i];
  endfunction
  function automatic logic [7:0] rev(input logic [7:0] x);
    for (int i = 0; i < 8; i++) rev[i] = x[7 - i];
  endfunction
  task automatic find(input logic [7:0] x, output logic [2:0] k);
    k = 0;
    for (int i = 0; i < 8; i++) begin
      if (!x[i]) continue;
      k = i[2:0];
      break;
    end
  endtask
  assign n = popcount(a);
  assign r = rev(a);
  always_comb find(a, first);
endmodule
