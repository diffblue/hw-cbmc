// Block-local variables of types that synthesis does not synthesize are
// declared with an error for their uses; their initializers are dropped,
// also if they call methods or system functions, as without covergroups.
// Only the constructions of covergroups in an initializer are checked
// (19.3): in an array of covergroup handles, a construction without a side
// effect is skipped with a warning.  The initializers of variables of
// types that cannot hold a covergroup handle are not searched, so a long
// one is synthesized as without covergroups.
module local_init_skipped(input logic clk, input logic [1:0] a);
  typedef enum {A, B} e_t;
  e_t e = A;
  class K; endclass
  covergroup cg(int z); coverpoint z; endgroup
  always @(posedge clk) begin automatic string s = e.name(); $display(s); end
  always @(posedge clk) begin automatic K h = new; end
  always @(posedge clk) begin automatic real r = $urandom_range(1, 2); $display(r); end
  always @(posedge clk) begin automatic cg cs[2] = '{new(a), new(1)}; end
  int r = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1;
endmodule
