// A call outside of a procedure that writes a static variable whose
// value from before a procedure reads (13.3.2, 13.4.2): the continuous
// assignment writes 'g.k' (and reads it after), the procedure reads the
// value that the last call left.  svsynth reports the write; the
// continuous assignment alone, or with a procedure that writes 'k' before
// it reads it, would be synthesized.
module err_static_write(input logic clk, input bit [3:0] a, output bit [3:0] y, z);
  function bit [3:0] g(input bit c, input bit [3:0] v);
    static bit [3:0] k;
    if (c) k = v;
    g = k;
  endfunction
  assign y = g(1'b1, a);
  always_ff @(posedge clk) z <= g(1'b0, a);
endmodule
