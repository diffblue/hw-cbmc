class myClass;
  function new(int x);
  endfunction
endclass

module main;
  myClass x;
  initial begin
    // 1800-2017 A.6.2: class_new in a blocking assignment
    x = new(1);
    x = new;
  end
endmodule
