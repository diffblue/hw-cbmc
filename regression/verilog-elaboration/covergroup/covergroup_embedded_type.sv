class C;
  bit [1:0] m;
  covergroup cov;
    coverpoint m;
  endgroup
  cov other;
  function new();
    cov = new;
  endfunction
endclass
module m;
endmodule
