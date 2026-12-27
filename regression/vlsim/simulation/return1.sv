module top;
  function void show(input int a);
    if(a == 1)
      return;
    $display("a = %d", a);
  endfunction

  function int triple(input int a);
    return a * 3;
  endfunction

  initial begin
    for(int i = 0; i < 3; i++)
      show(i);
    $display("triple = %d", triple(7));
  end
endmodule
