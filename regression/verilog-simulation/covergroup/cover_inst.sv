// Covergroups (19.3): a covergroup of a module is a type of each instance
// of the module; a covergroup of a package is one type.
package p;
  covergroup pcg (ref logic [3:0] x) @(x);
    cx : coverpoint x { bins lo = {[0:7]}; bins hi = {[8:15]}; }
  endgroup
endpackage

module m #(parameter int N = 1) (input logic clk, input logic [3:0] d);
  covergroup cg @(posedge clk);
    cd : coverpoint d { bins b[N] = {[0:15]}; }    // N bins of 16/N values
  endgroup
  cg g = new;
  function real cov();  return g.get_inst_coverage(); endfunction
  function real tcov(); return cg::get_coverage(); endfunction
endmodule

module top;
  import p::*;
  logic clk = 0;
  logic [3:0] d1, d2;
  m #(2) u1 (clk, d1);
  m #(4) u2 (clk, d2);
  pcg g1 = new(d1);
  p::pcg g2;

  always #5 clk = ~clk;

  initial begin
    g2 = new(d2);
    d1 = 3; d2 = 3;
    #10;
    // the clock edge at 5: u1 has b[0] = {0..7} of 2 bins: 50;
    // u2 has b[0] = {0..3} of 4 bins: 25; each is the only instance of its type
    $display("%0.0f %0.0f %0.0f %0.0f", u1.cov(), u2.cov(), u1.tcov(), u2.tcov());
    d1 = 12;
    #10;
    // u1: b[1] = {8..15}: 100; u2: 3 again: 25
    $display("%0.0f %0.0f", u1.cov(), u2.cov());
    // p::pcg has two instances: g1 saw d1 = 3, 12: 100; g2 saw d2 = 3: 50;
    // the type: 75
    $display("%0.0f %0.0f %0.0f", g1.get_inst_coverage(), g2.get_inst_coverage(), pcg::get_coverage());
    // three types: (75 + 100 + 25)/3 = 66.67
    $display("%0.2f", $get_coverage());
    $finish;
  end
endmodule
