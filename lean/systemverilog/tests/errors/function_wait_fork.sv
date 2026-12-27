// wait fork blocks: not in a function (13.4.4)
module m;
  function void f;
    wait fork;
  endfunction
endmodule
