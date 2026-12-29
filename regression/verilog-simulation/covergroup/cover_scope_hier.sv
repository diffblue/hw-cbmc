// Covergroups of one name in two modules are two types (19.3, 3.13): a
// hierarchical reference to the instance of a covergroup checks the
// arguments of 'sample' against the sample function of its own type, and
// samples that instance (23.6).
module a;
  covergroup cg with function sample(bit [1:0] x, bit y);
    coverpoint x;
    coverpoint y;
  endgroup
  cg c = new;
endmodule

module b;
  covergroup cg with function sample(bit [2:0] x);
    coverpoint x;
  endgroup
  cg c = new;
endmodule

module top;
  a i_a();
  b i_b();
  initial begin
    i_a.c.sample(3, 1);
    i_b.c.sample(2);
    i_b.c.sample(4);
    // a: (1 of 4 + 1 of 2) / 2 bins; b: 2 of 8 bins
    $display("%0.2f %0.2f", i_a.c.get_inst_coverage(), i_b.c.get_inst_coverage());
  end
endmodule
