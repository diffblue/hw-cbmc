// 19.5: a variable in a with expression (19.5.1.1)
module m;
  logic [3:0] a;
  int k;
  covergroup cg;
    coverpoint a { bins lo[] = {[0:7]} with (item > k); }
  endgroup
endmodule
