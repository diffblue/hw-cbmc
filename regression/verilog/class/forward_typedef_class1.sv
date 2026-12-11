module main;
  // 1800-2017 6.18: forward typedef of a class
  typedef class C2;

  class C1;
    C2 c;
  endclass

  class C2;
    C1 c;
  endclass
endmodule
