module m;
  logic clk;
  logic [3:0] a, b;
  real r;
  covergroup cg @(posedge clk);
    ca : coverpoint a;
    cb : coverpoint b;
    x : cross ca, cb {
      function CrossQueueType f(int lim);
        f.push_back('{1, 2});
      endfunction
      bins y = f(3);
    }
  endgroup
endmodule
