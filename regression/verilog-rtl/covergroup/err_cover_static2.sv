// The calls that synthesis skips with a covergroup (19.8) have a side
// effect if they write a static variable that keeps its value: one that a
// call may read before it writes it (13.3.1, 13.3.2, 13.4.2).  This is
// the analysis that decides which static variables svsynth makes of
// signals.  Without side effects: 'k' of 'f1' is written on both branches
// of an 'if' before it is read, the static local 's' of a block of 'f3'
// is written before it is read, and the result variable of 'f4' is
// assigned after a statement that does not write it.  Error: the result
// variable of 'f2' keeps its value on the path without 'return', which
// returns the value of the previous call; 'return 1' writes it.
module err_cover_static2(input logic clk, input logic [1:0] a);
  function int f1(logic [1:0] v); int k; if (v == 0) k = 1; else k = 2; return k + v; endfunction
  function int f2(logic [1:0] v); if (v != 0) return 1; endfunction
  function int f3(logic [1:0] v); begin : b int s; s = v; f3 = s; end endfunction
  function int f4(logic [1:0] v); $display("f4"); f4 = v; f4 = f4 + 1; endfunction
  covergroup cg with function sample(int v); coverpoint v; endgroup
  cg c = new;
  always @(posedge clk) begin
    c.sample(f1(a));
    c.sample(f2(a));
    c.sample(f3(a));
    c.sample(f4(a));
  end
endmodule
