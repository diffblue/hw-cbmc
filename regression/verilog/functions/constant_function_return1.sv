module main;

  function int fun(int val);
    if(val == 0)
      return 10;
    for(int i = 0; i < 10; i = i + 1)
      if(i == val)
        return i * 2;
    return 100;
  endfunction

  localparam p0 = fun(0);
  localparam p1 = fun(3);
  localparam p2 = fun(20);

  always assert property (p0 == 10 && p1 == 6 && p2 == 100);

endmodule
