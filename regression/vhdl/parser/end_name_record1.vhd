-- IEEE 1076-2008 5.3.3: the simple name after "end record" shall
-- repeat the identifier of the type declaration
entity end_name_record1 is end;
architecture rtl of end_name_record1 is
  type pair_t is record first, second : bit;
  end record wrong;
begin
end;
