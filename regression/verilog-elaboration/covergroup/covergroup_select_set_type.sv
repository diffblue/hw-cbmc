// 19.6.1.4: the type of a cross set expression is the CrossQueueType of
// the cross; another type needs a cast
module m;
  logic [3:0] a, b;
  covergroup cg (int q[$]);
    x : cross a, b { bins y = q; }
  endgroup
endmodule
