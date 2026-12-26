// 1800-2017 A.6.8: the body of a loop is a statement_or_null
module main;

  // constant function with a loop with a null body
  function automatic int first_bit(input int x);
    int i;
    for(i = 0; i < 32 && !x[i]; i = i + 1)
      ;
    first_bit = i;
  endfunction

  parameter P = first_bit(8);

  int i;

  initial begin
    for(i = 0; i < 5; i++) ;
    assert(i == 5);
    assert(P == 3);
  end

endmodule
