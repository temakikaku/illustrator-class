// ① 把 Firebase 主控台「專案設定 → 你的應用程式 → SDK 設定」裡的 firebaseConfig 貼到下面，取代整個大括號內容。
export const firebaseConfig = {
  apiKey: "AIzaSyAzPFoiKtrTV5wAn22gnFhaIB4pi3OoAac",
  authDomain: "illustrator-class.firebaseapp.com",
  projectId: "illustrator-class",
  storageBucket: "illustrator-class.firebasestorage.app",
  messagingSenderId: "526575225226",
  appId: "1:526575225226:web:671ff5996520184a182073",
  measurementId: "G-S8G44X7B9E",
  // 展覽館多人同步用的 Realtime Database（Firebase 主控台 → Realtime Database 上方的網址）
  databaseURL: "https://illustrator-class-default-rtdb.asia-southeast1.firebasedatabase.app"
};

// ② 老師的登入 Email（可以填多位）。必須和 Firebase Authentication 裡建立的老師帳號一致，
//    也必須和 firestore.rules 裡的 isTeacher() 名單一致。
export const TEACHER_EMAILS = ["temaki@gmail.com"];

// ③ 學生帳號用的虛擬網域，不需要真的存在，也不會寄信。一般不用改。
//    若要改，firestore.rules 裡的 studentDomain() 也要一起改。
export const STUDENT_DOMAIN = "students.illustrator-class.app";
