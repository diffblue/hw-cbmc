// Covergroups (19) are simulation constructs: the declarations, the
// instances, and the statements that construct, sample or configure them
// are ignored with a warning; the rest of the design is synthesized.
package cov_pkg;
  covergroup level_cg (ref logic [3:0] v) @(v);
    coverpoint v { bins lo = {[0:7]}; bins hi = {[8:15]}; }
  endgroup
endpackage

module counter(input logic clk, input logic rst, input logic en, output logic [3:0] q);
  // sampled at the clock
  covergroup count_cg @(posedge clk);
    option.per_instance = 1;
    cq : coverpoint q iff (!rst) {
      bins zero = {0};
      bins mid[2] = {[1:14]};
      bins max = {15};
      bins wrap = (15 => 0);
    }
    ce : coverpoint en;
    cross cq, ce;
  endgroup

  // sampled by the design
  covergroup en_cg with function sample(bit e);
    coverpoint e;
  endgroup

  // sampled at the begin and at the end of the named block of the
  // always_ff procedure (block events, 19.3)
  covergroup upd_cg @@(begin upd or end upd);
    coverpoint q;
  endgroup

  count_cg cov = new;
  en_cg ecov;
  cov_pkg::level_cg lcov = new(q);
  upd_cg ucov = new;

  initial begin
    ecov = new;
    ecov.option.at_least = 2;
    count_cg::type_option.weight = 2;
    $set_coverage_db_name("cov.db");
  end

  always_ff @(posedge clk) begin : upd
    if (rst) q <= '0;
    else if (en) q <= q + 4'd1;
    ecov.sample(en);
    if (rst) cov.stop();
    else cov.start();
  end
endmodule
