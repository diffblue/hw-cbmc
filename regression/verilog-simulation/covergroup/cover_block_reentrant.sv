// Block event expressions (19.3): the coverpoint of an instance that
// samples at the end of f calls f, so that the instance would be sampled
// again while it is sampled: a run-time error (19.8).
module top;
  int a;
  function int f(int v); return v; endfunction
  covergroup cg @@(end f);
    coverpoint f(a);
  endgroup
  cg c = new;
  initial a = f(1);
endmodule
