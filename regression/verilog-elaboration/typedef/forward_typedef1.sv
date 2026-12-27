// forward typedefs, 1800-2017 6.18
typedef my_int_t;
typedef enum my_enum_t;
typedef struct my_struct_t;
typedef union my_union_t;
typedef class my_class_t;

typedef int my_int_t;
typedef enum { A, B } my_enum_t;
typedef struct packed { bit [7:0] x; } my_struct_t;
typedef union packed { bit [7:0] x; } my_union_t;
class my_class_t;
endclass

// repeated forward typedefs are allowed
typedef my_int_t;
typedef enum my_enum_t;

module main;
  my_int_t i;
  my_struct_t s;
  p1: assert final ($bits(i) == 32);
  p2: assert final ($bits(s) == 8);
endmodule
