// 19.5: a const ref argument is a ref argument
module m;
  logic [3:0] a;
  covergroup cg (const ref int lim);
    coverpoint a { bins lo = {lim}; }
  endgroup
endmodule
