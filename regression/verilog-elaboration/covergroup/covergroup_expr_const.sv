// 19.5: a const variable that is not a constant of the enclosing class
module m;
  logic [3:0] a;
  const int lim = 3;
  covergroup cg;
    coverpoint a { bins lo = {lim}; }
  endgroup
endmodule
