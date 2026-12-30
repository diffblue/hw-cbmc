// A static function whose result variable every call writes in a loop,
// bit by bit, before it is read (13.4.1, 13.4.2).  svsynth decides before
// synthesis which static variables a call may read before it writes them,
// and a write of a part of a variable does not count as a write of the
// variable, so 'rev.rev' may be made of signals; the calls from a
// continuous assignment and from a procedure are synthesized all the same,
// with the values of fresh variables.
module static_cont(input logic clk, input bit [3:0] a, output bit [3:0] y, z);
  function bit [3:0] rev(input bit [3:0] v);
    for (int i = 0; i < 4; i++) rev[i] = v[3 - i];
  endfunction
  assign y = rev(a);
  always_ff @(posedge clk) z <= rev(a + 4'd1);
endmodule
