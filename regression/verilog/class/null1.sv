class myClass;
endclass

module main;
  myClass x;
  // 1800-2017 8.4: class handles can be compared with null
  initial if(x == null) x = new;
  initial if(null != x) x = null;
endmodule
